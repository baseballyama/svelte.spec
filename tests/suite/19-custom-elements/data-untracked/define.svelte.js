export const shared = $state({ v: 0 });

if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-untracked')) {
	customElements.define(
		'ce-t-data-untracked',
		class extends HTMLElement {
			set foo(value) {
				console.log(`set ${value} ${shared.v} ${$effect.tracking()}`);
			}
		}
	);
}
