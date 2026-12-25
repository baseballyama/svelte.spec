<script>
	import { getter, set } from './helpers.js';
	import Child from './Child.svelte';

	let v = $state(7);
	let el = $state(undefined);
	let w = $state(undefined);
	let a = $state('a');
	let tag = $state('b');
	const f0 = getter(0, [1]);
</script>

<svelte:window bind:innerWidth={w} bind:innerHeight={w} bind:outerWidth={w} bind:outerHeight={w} bind:scrollX={w} bind:scrollY={w} bind:online={w} bind:devicePixelRatio={w} bind:this={el} />
<svelte:document bind:activeElement={w} bind:fullscreenElement={w} bind:pointerLockElement={w} bind:visibilityState={w} />
<input bind:indeterminate={v} bind:focused={v} bind:this={el} bind:value={a} />
<input type="file" bind:files={v} />
<div bind:clientWidth={v} bind:clientHeight={v} bind:offsetWidth={v} bind:offsetHeight={v} bind:contentRect={v} bind:contentBoxSize={v} bind:borderBoxSize={v} bind:devicePixelContentBoxSize={v} bind:focused={v} bind:this={el}>d</div>
<div bind:clientWidth={null, set} bind:clientHeight={null, set} bind:offsetWidth={null, set} bind:offsetHeight={null, set} bind:contentRect={null, set} bind:contentBoxSize={null, set} bind:borderBoxSize={null, set} bind:devicePixelContentBoxSize={null, set} bind:focused={null, set} bind:this={f0, set}>d</div>
<svelte:element this={tag} bind:clientWidth={v} bind:clientHeight={v} bind:offsetWidth={v} bind:offsetHeight={v} bind:contentRect={v} bind:contentBoxSize={v} bind:borderBoxSize={v} bind:devicePixelContentBoxSize={v} bind:focused={v} bind:this={el}>e</svelte:element>
<audio bind:currentTime={v} bind:paused={v} bind:volume={v} bind:muted={v} bind:playbackRate={v} bind:duration={v} bind:buffered={v} bind:seekable={v} bind:played={v} bind:seeking={v} bind:ended={v} bind:readyState={v}></audio>
<video bind:currentTime={v} bind:paused={v} bind:volume={v} bind:muted={v} bind:playbackRate={v} bind:duration={v} bind:buffered={v} bind:seekable={v} bind:played={v} bind:seeking={v} bind:ended={v} bind:readyState={v} bind:videoWidth={v} bind:videoHeight={v} bind:clientWidth={f0, set}></video>
<img bind:naturalWidth={v} bind:naturalHeight={v} />
<select bind:clientWidth={v} bind:this={el}><option>a</option></select>
<Child bind:this={el} />
<Child bind:this={f0, set} />
