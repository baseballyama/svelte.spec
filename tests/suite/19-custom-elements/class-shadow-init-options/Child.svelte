<svelte:options
	customElement={{
		tag: 'ce-t-shadow-init-options',
		shadow: { mode: 'open', delegatesFocus: true, clonable: true, serializable: true, slotAssignment: 'manual' },
		extend: (C) =>
			class extends C {
				attachShadow(init) {
					this.init = init;
					return super.attachShadow(init);
				}
			}
	}}
/>

<h1>Hello world!</h1>
