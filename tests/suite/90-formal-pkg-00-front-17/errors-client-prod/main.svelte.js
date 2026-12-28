import { mount, flushSync, getContext, onMount, createEventDispatcher, getAbortSignal, fork, hydratable, untrack } from 'svelte';
import { createBubbler } from 'svelte/legacy';
import { SvelteMap, createSubscriber } from 'svelte/reactivity';
import { code } from './code.js';
import Empty from './Empty.svelte';
import Fail2 from './Fail2.svelte';
import Fail13 from './Fail13.svelte';
import Fail15 from './Fail15.svelte';
import Fail17 from './Fail17.svelte';
import Fail18 from './Fail18.svelte';

let n = $state(0);
const p = $state({ a: 0 });
const map = new SvelteMap();
const self = $derived(reread());
function reread() {
	return self;
}
/** @param {() => unknown} f */
function derive(f) {
	const d = $derived.by(f);
	return d;
}
function effect() {
	$effect(() => {});
}
function inspect() {
	$inspect(n).with(() => {});
}
// the implementation may evaluate the inspected expressions again outside the eager effect (sec-evaluateinspect): only the first evaluation counts
/** @param {() => unknown} f */
function inspected(f) {
	let result;
	$effect.root(() => {
		$inspect((result ??= code(f))).with(() => {});
	})();
	return result;
}
/** @param {() => unknown} f */
function inspectedWith(f) {
	let result;
	$effect.root(() => {
		$inspect(1).with(((result = code(f)), () => {}));
	})();
	return result;
}
// a derived that is not read before the teardown (Annex F: a second read of a derived that reads itself)
const fresh = $derived(rereadFresh());
function rereadFresh() {
	return fresh;
}
let deep = $state(false);
const again = $derived(deep ? rereadAgain() : 0);
function rereadAgain() {
	return again;
}
function selfAgain() {
	if (again !== 0) return 'no first value';
	deep = true;
	return code(() => again);
}
/** @param {() => unknown} f */
function teardown(f) {
	let result;
	const destroy = $effect.root(() => {
		$effect(() => {
			n;
			return () => {
				result ??= code(f);
			};
		});
	});
	flushSync();
	n++;
	flushSync();
	destroy();
	return result;
}
function loop() {
	const destroy = $effect.root(() => {
		$effect(() => {
			n++;
		});
	});
	try {
		flushSync();
	} finally {
		destroy();
	}
}
function subscriber() {
	let update;
	const subscribe = createSubscriber((u) => {
		update = u;
	});
	const destroy = $effect.root(() => {
		$effect(() => subscribe());
	});
	flushSync();
	const result = code(() => derive(() => update()));
	destroy();
	return result;
}
/** @param {any} C */
function mounted(C) {
	return code(() => {
		mount(C, { target: document.createElement('div') });
		flushSync();
	});
}
export function all() {
	const codes = {};
	codes['state.unsafe-mutation.derived'] = code(() => derive(() => (n = 1)));
	codes['state.unsafe-mutation.proxy'] = code(() => derive(() => (p.a = 1)));
	codes['state.unsafe-mutation.template'] = mounted(Fail2);
	codes['state.proxy.define-fixed'] = code(() => Object.defineProperty(p, 'b', { get: () => 1 }));
	codes['define without a value'] = code(() => Object.defineProperty(p, 'b', { enumerable: true }));
	codes['define in a derived'] = code(() => derive(() => Object.defineProperty(p, 'a', { value: 1 })));
	codes['delete in a derived'] = code(() => derive(() => delete p.a));
	codes['state.proxy.prototype-fixed'] = code(() => Object.setPrototypeOf(p, null));
	codes['effect.orphan'] = code(effect);
	codes['effect.unowned-derived'] = code(() => derive(effect));
	codes['effect.in-teardown'] = teardown(effect);
	codes['effect.update-depth'] = code(loop);
	codes['effect.pending.outside'] = code(() => $effect.pending());
	codes['each.key.duplicate'] = mounted(Fail13);
	codes['context.outside'] = code(() => getContext('a'));
	codes['context.create.missing'] = mounted(Fail15);
	codes['lifecycle.outside'] = code(() => onMount(() => {}));
	codes['lifecycle.legacy-only'] = mounted(Fail17);
	codes['svelte-boundary.reset-onerror'] = mounted(Fail18);
	codes['legacy.dispatcher.outside'] = code(() => createEventDispatcher());
	codes['legacy.api.create-bubbler'] = code(() => createBubbler());
	codes['lib.reactivity.unsafe-mutation'] = code(() => derive(() => map.set(1, 2)));
	codes['lib.reactivity.subscriber.update-unsafe'] = subscriber();
	codes['async.abort.outside-reaction'] = code(() => getAbortSignal());
	codes['diag.experimental_async_required.fork'] = code(() => fork(() => {}));
	codes['diag.experimental_async_required.hydratable'] = code(() => hydratable('k', () => 1));
	return codes;
}
