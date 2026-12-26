<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ naturalWidth: "w", naturalHeight: "h" }, { naturalWidth: "w", naturalHeight: "h" }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<img
		data-scene="0"
		alt=""
		bind:naturalWidth={null, (v) => { call('naturalWidth', v, values[0].naturalWidth); values[0].naturalWidth = v; }}
		bind:naturalHeight={null, (v) => { call('naturalHeight', v, values[0].naturalHeight); values[0].naturalHeight = v; }}
	/>
{:else if c.scene === 1}
	<img
		data-scene="1"
		alt=""
		bind:naturalWidth={values[1].naturalWidth}
		bind:naturalHeight={values[1].naturalHeight}
	/>
{/if}
