<script>
	import { c as x, a as y } from './Child.svelte';
	let n = $state.raw('1');
	export function set(next) {
		({ n } = next);
	}
</script>

{@render x(n)}{@render y(n)}
