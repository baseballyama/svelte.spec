<script>
	let count = $state(0);
	export const label = 'counter';
	export function increment() {
		count += 1;
	}
	export { count };
</script>

<p>{count}</p>
