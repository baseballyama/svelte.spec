// A check of the model by itself (spec/93-annex-d-formal/02-model.md, "Agreement on a lost effect"): after a flush that
// completes, every live effect is clean and has seen the current values of its dependencies. This is what Theorems G
// and A'' of Annex D.1 state. Differential testing cannot show a violation that the model and the reference share.

import { Flush, agent } from './reactivity.js';

/** Whether derived, brought up to date, would have another value (evaluate: its function, without side effects) */
function isStale(derived, evaluate) {
	const changed = derived.Deps.some(
		({ signal, version }) => signal.Version !== version || (signal.type === 'derived' && isStale(signal, evaluate))
	);
	return changed && evaluate(derived) !== derived.Value;
}

/** The effects below effect that a completed flush should not have left as they are */
export function outdatedEffects(effect, evaluate, out = []) {
	if (effect.Destroyed || effect.Inert) return out;
	if (effect.Kind !== 'root') {
		if (effect.Status !== 'clean') out.push({ effect, why: 'pending' });
		else if (
			effect.Deps.some(
				({ signal, version }) => signal.Version !== version || (signal.type === 'derived' && isStale(signal, evaluate))
			)
		) {
			out.push({ effect, why: 'unaware' });
		}
	}
	for (const child of effect.Children) outdatedEffects(child, evaluate, out);
	return out;
}

/** Flush(fn), followed by the check if the flush completes and is not nested in an effect or a teardown */
export function checkedFlush(fn, roots, evaluate, report) {
	const outer = agent.ActiveEffect === null && !agent.InTeardown;
	const result = Flush(fn);
	if (outer) for (const root of roots) for (const { why } of outdatedEffects(root, evaluate)) report(why);
	return result;
}
