import { mount, flushSync, getContext, onMount, createEventDispatcher, getAbortSignal, fork, hydratable, untrack } from 'svelte';
import { createBubbler } from 'svelte/legacy';
import { SvelteMap, createSubscriber } from 'svelte/reactivity';
import { code } from './code.js';
import Empty from './Empty.svelte';
import Fail2 from './Fail2.svelte';
import Fail21 from './Fail21.svelte';
import Fail25 from './Fail25.svelte';
import Fail26 from './Fail26.svelte';
import Fail27 from './Fail27.svelte';
import Fail28 from './Fail28.svelte';
import Fail29 from './Fail29.svelte';
import Fail31 from './Fail31.svelte';
import Fail33 from './Fail33.svelte';
import Fail34 from './Fail34.svelte';
import Fail35 from './Fail35.svelte';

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
	codes['inspect.unsafe-mutation'] = inspected(() => (n = 1));
	codes['set a property in an inspected expression'] = inspected(() => (p.a = 1));
	codes['delete in an inspected expression'] = inspected(() => delete p.a);
	codes['untrack in an inspected expression'] = inspected(() => untrack(() => (p.a = 1)));
	codes['the callback expression'] = inspectedWith(() => (n = 1));
	codes['state.proxy.prototype-fixed'] = code(() => Object.setPrototypeOf(p, null));
	codes['derived.self-reference'] = code(() => self);
	codes['self-reference in a later evaluation'] = selfAgain();
	codes['self-reference in a teardown'] = teardown(() => fresh);
	codes['effect.orphan'] = code(effect);
	codes['effect.unowned-derived'] = code(() => derive(effect));
	codes['effect.in-teardown'] = teardown(effect);
	codes['effect.update-depth'] = code(loop);
	codes['effect.pending.outside'] = code(() => $effect.pending());
	codes['props.rest.readonly'] = mounted(Fail21);
	codes['inspect.orphan'] = code(() => $inspect(n));
	codes['$inspect in a derived without an owner'] = code(() => derive(inspect));
	codes['$inspect in a teardown'] = teardown(inspect);
	codes['store.sub.invalid-shape'] = mounted(Fail25);
	codes['each.key.duplicate'] = mounted(Fail26);
	codes['each.key.volatile'] = mounted(Fail27);
	codes['snippet.value.stringify'] = mounted(Fail28);
	codes['render.nullish'] = mounted(Fail29);
	codes['context.outside'] = code(() => getContext('a'));
	codes['context.create.missing'] = mounted(Fail31);
	codes['lifecycle.outside'] = code(() => onMount(() => {}));
	codes['lifecycle.legacy-only'] = mounted(Fail33);
	codes['svelte-element.invalid-this-value'] = mounted(Fail34);
	codes['svelte-boundary.reset-onerror'] = mounted(Fail35);
	codes['api.misuse.new'] = code(() => new Empty({ target: document.createElement('div') }));
	codes['api.misuse.legacy-methods'] = code(() => mount(Empty, { target: document.createElement('div') }).$set({}));
	codes['legacy.dispatcher.outside'] = code(() => createEventDispatcher());
	codes['legacy.api.create-bubbler'] = code(() => createBubbler());
	codes['lib.reactivity.unsafe-mutation'] = code(() => derive(() => map.set(1, 2)));
	codes['lib.reactivity.subscriber.update-unsafe'] = subscriber();
	codes['async.abort.outside-reaction'] = code(() => getAbortSignal());
	codes['diag.experimental_async_required.fork'] = code(() => fork(() => {}));
	codes['diag.experimental_async_required.hydratable'] = code(() => hydratable('k', () => 1));
	return codes;
}
