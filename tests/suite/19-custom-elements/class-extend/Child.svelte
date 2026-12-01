<script module>
	export const calls = [];
</script>

<svelte:options
	customElement={{
		tag: 'ce-t-extend',
		extend: (C) => {
			calls.push(C);
			return class extends C {
				static formAssociated = true;
				greet() {
					return 'hello ' + this.name;
				}
			};
		}
	}}
/>

<script>
	let { name = 'fallback' } = $props();
</script>

<p>{name}</p>
