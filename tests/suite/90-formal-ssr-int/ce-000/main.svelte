<script module>
	/** The values of the attributes in the two steps (shared by the instances of the test). */
	const S = [{ "foo": "server", "bar": null, "baz": "b" }, { "foo": "client", "bar": "1", "baz": "a" }];

	globalThis.__ssr_int_ce_1_0 = [];
	if (typeof customElements !== 'undefined' && !customElements.get('x-ssr-int-1-0'))
		customElements.define(
			'x-ssr-int-1-0',
			class extends HTMLElement {
				set foo(v) {
					globalThis.__ssr_int_ce_1_0.push(["foo", v]);
					this._foo = v;
				}
				get foo() {
					return this._foo;
				}
				set baz(v) {
					globalThis.__ssr_int_ce_1_0.push(["baz", v]);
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

<output><x-ssr-int-1-0 foo={S[start].foo} bar={S[start].bar} baz={S[start].baz}></x-ssr-int-1-0></output>
