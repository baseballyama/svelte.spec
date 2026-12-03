<script module>
	export const calls = [];

	const greeting = 'hello';
</script>

<svelte:options
	customElement={{
		tag: 'ce-t-define-hmr-extend-module',
		extend: (C) => {
			calls.push(C);
			return class extends C {
				greet() {
					return `${greeting} ${this.name}`;
				}
			};
		}
	}}
/>

<script>
	let { name = 'fallback' } = $props();
</script>

<p>{name}</p>
