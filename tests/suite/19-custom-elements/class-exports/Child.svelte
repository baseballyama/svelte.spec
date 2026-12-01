<svelte:options customElement="ce-t-exports" />

<script>
	let count = $state(0);

	export const label = 'exported';
	const x = 5;
	export { x as y };

	export function increment() {
		count += 1;
		return count;
	}
</script>

<p>{count}</p>
