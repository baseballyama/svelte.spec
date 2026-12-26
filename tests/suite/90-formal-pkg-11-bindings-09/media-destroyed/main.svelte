<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ duration: undefined, seeking: undefined, ended: undefined, readyState: undefined, videoWidth: undefined, videoHeight: undefined, buffered: undefined, seekable: undefined, played: undefined }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<video
		data-scene="0"
		bind:duration={null, (v) => { call('duration', v, values[0].duration); values[0].duration = v; }}
		bind:seeking={null, (v) => { call('seeking', v, values[0].seeking); values[0].seeking = v; }}
		bind:ended={null, (v) => { call('ended', v, values[0].ended); values[0].ended = v; }}
		bind:readyState={null, (v) => { call('readyState', v, values[0].readyState); values[0].readyState = v; }}
		bind:videoWidth={null, (v) => { call('videoWidth', v, values[0].videoWidth); values[0].videoWidth = v; }}
		bind:videoHeight={null, (v) => { call('videoHeight', v, values[0].videoHeight); values[0].videoHeight = v; }}
		bind:buffered={null, (v) => { call('buffered', v, values[0].buffered); values[0].buffered = v; }}
		bind:seekable={null, (v) => { call('seekable', v, values[0].seekable); values[0].seekable = v; }}
		bind:played={null, (v) => { call('played', v, values[0].played); values[0].played = v; }}
	></video>
{/if}
