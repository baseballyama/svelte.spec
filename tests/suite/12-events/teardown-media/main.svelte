<script>
	let show = $state(true);
	let video = $state();
	export function get() {
		return video;
	}
</script>

{#if show}
	<video bind:this={video} onplay={() => console.log('play')}></video>
{/if}
<button onclick={() => (show = false)}>hide</button>
