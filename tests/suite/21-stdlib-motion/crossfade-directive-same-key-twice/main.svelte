<script>
	import { crossfade } from 'svelte/transition';

	const [send, receive] = crossfade({
		duration: 100,
		fallback(node, params, intro) {
			console.log('fallback ' + node.id + ' ' + intro);
			return { duration: 50 };
		}
	});
	let moved = $state(false);
</script>

<button onclick={() => (moved = !moved)}>move</button>
{#if !moved}<p id="a" out:send={{ key: 1 }}></p>{/if}
{#if moved}<p id="b" in:receive={{ key: 1 }}></p>{/if}
{#if moved}<p id="c" in:receive={{ key: 1 }}></p>{/if}
