<svelte:options
	customElement={{
		tag: 'ce-t-extend-method',
		extend: (CeClass) => {
			return class extends CeClass {
				updateFoo(value) {
					this.foo = value;
				}
			};
		}
	}}
/>

<script>
	export let foo;
</script>

<p>{foo}</p>
