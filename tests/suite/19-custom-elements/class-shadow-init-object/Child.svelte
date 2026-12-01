<svelte:options
	customElement={{
		tag: 'ce-t-shadow-init',
		shadow: { mode: 'closed' },
		extend: (C) =>
			class extends C {
				attachShadow(init) {
					this.init = init;
					this.root = super.attachShadow(init);
					return this.root;
				}
			}
	}}
/>

<p>closed</p>
<slot />

<style>
	p {
		color: red;
	}
</style>
