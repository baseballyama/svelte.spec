<script>
	import { a } from './Child.svelte';
	let n = $state.raw(1);
	export function set(next) {
		({ n } = next);
	}
</script>

{@render a(n)}{@render a('x', { q: n })}
