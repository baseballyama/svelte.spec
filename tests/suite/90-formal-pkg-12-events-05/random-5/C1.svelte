<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<svelte:window onping={h(11)} onpointerentercapture={h(12)} onwheelcapture={h(13)} />
{#if s.v[0]}
	<div data-k="1" onwheelcapture={h(10)} use:run={fires('ping', true)}>
		<audio data-k="2" onping={h(1)}></audio>
		<video data-k="3" onwheelcapture={h(2)} onpingcapture={h(3)}></video>
		<C2 />
	</div>
{/if}
