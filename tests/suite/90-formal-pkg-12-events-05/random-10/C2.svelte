<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<svelte:document onpointerdown={h(35)} />
{#if s.v[1]}
	<video data-k="1" onwheel={h(1)} onpointerentercapture={h(2)} onping={h(3)}></video>
{:else}
	<C3 />
	<div data-k="5" onclickcapture={h(12)} onpingcapture={h(13)} onclick={h(14)}>
		<input data-k="6" type="checkbox" onchange={h(11)} bind:checked={s.v[2]} />
	</div>
{/if}
{#if s.v[2]}
	{#if s.v[0]}
		<video data-k="7" onpointerenter={h(15)} onwheel={h(16)} onpingcapture={h(17)}></video>
	{/if}
	<C4 />
{:else}
	{#if s.v[0]}
		<video data-k="9" onclickcapture={h(24)} onwheel={h(25)}></video>
		<audio data-k="10" onpointerenter={h(26)}></audio>
	{/if}
	<div data-k="11" onpointerdown={h(27)} onpointerenter={h(28)}></div>
	<div data-k="12" onpointerdown={h(33)} onpointerenter={h(34)} use:run={fires('ping', true)}>
		<div data-k="13" onpointerenter={h(29)} onpointerentercapture={h(30)} onpingcapture={h(31)}></div>
		<div data-k="14" onpointerdown={h(32)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	</div>
{/if}
