<svelte:options
	customElement={{
		tag: 'ce-t-config-scope-extend-state-write',
		extend: (C) =>
			class extends C {
				increment() {
					count += 1;
				}
			}
	}}
/>

<script module>
	let count = $state(1);

	export function reset() {
		count = 1;
	}
</script>

<p>{count}</p>
