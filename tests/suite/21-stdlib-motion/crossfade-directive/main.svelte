<script>
	import { crossfade } from 'svelte/transition';
	const [send, receive] = crossfade({
		duration: 200,
		fallback: () => ({ duration: 100, css: (t) => `opacity: ${t}` })
	});
	let which = $state('a');
</script>

<button onclick={() => (which = which === 'a' ? 'b' : 'a')}>swap</button>
<button onclick={() => (which = null)}>hide</button>
{#if which === 'a'}
	<p id="a" in:receive={{ key: 1 }} out:send={{ key: 1 }}>a</p>
{:else if which === 'b'}
	<p id="b" in:receive={{ key: 1 }} out:send={{ key: 1 }}>b</p>
{/if}
