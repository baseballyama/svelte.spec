<script module>
	/** The values of the attributes in the two steps (shared by the instances of the test). */
	const S = [{ "foo": "server", "bar": "a", "baz": "1", "qux": undefined }, { "foo": "client", "bar": { "v": "1" }, "baz": "a", "qux": "b" }];

	globalThis.__ssr_int_ce_1_4 = [];
	if (typeof customElements !== 'undefined' && !customElements.get('x-ssr-int-1-4'))
		customElements.define(
			'x-ssr-int-1-4',
			class extends HTMLElement {
				set baz(v) {
					globalThis.__ssr_int_ce_1_4.push(["baz", v]);
					this._baz = v;
				}
				get baz() {
					return this._baz;
				}
			}
		);
</script>

<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '' };
	export const api = { Self, hydrate, unmount, pre, S };
</script>

<output><x-ssr-int-1-4 foo={S[start].foo} bar={S[start].bar} baz={S[start].baz} qux={S[start].qux}></x-ssr-int-1-4></output>
