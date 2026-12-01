<script module>
	let shared = 'module';
</script>

<script>
	let count = $state(0);
	const doubled = $derived(count * 2);
	const label = 'counter';

	export const version = 1;
	export function increment() {
		count += 1;
	}
	export class Thing {}
	export { count, doubled, label as name, shared };
</script>

<p>{count} {doubled}</p>
