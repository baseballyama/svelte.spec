<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C13 from './C13.svelte';
</script>

<C13 />
{#if s.v[2]}
	<video data-k="61" onwheelcapture={h(135)}></video>
{:else}
	<audio data-k="62" onpointerentercapture={h(136)}></audio>
{/if}
{#if s.v[1]}
	<div data-k="63" onpointerdown={h(137)}></div>
	<div data-k="64" onpointerentercapture={h(138, 'stop')} onclick={h(139)}></div>
{:else}
	<div data-k="65" onclick={h(140)} onpingcapture={h(141, 'stop')} onpointerenter={h(142)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
{/if}
