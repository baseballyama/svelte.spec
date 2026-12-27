<svelte:options runes />

<script>
	import { called, get, say } from './run.js';
	let { p } = $props();
	get(71, 'b');
	get(72, 'w70');
	get(73, 'b');
	$effect(() => {
		called('$effect', 75);
		say(74, 6);
	});
	export function x() {
		return p;
	}
</script>

t76;t77;{7};
