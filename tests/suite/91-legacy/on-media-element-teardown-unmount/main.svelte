<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let target;
	let instance;
	let video;
</script>

<button class="mount" on:click={() => { instance = mount(Child, { target }); video = target.querySelector('video'); }}>mount</button>
<button class="unmount" on:click={() => unmount(instance)}>unmount</button>
<button class="play" on:click={() => video.dispatchEvent(new Event('play'))}>play</button>
<div bind:this={target}></div>
