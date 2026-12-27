<script>
	import { log, boom, act } from './helpers.js';

	let name = $state('section');
	let w = $state(undefined);
</script>

<svelte:window onkeydown={boom} bind:innerWidth={w} /><svelte:document onclick={boom} /><svelte:body use:act /><svelte:element this={log('this', name)} data-a={log('attribute', 1)} class:on={true}>in {#if true}<b>b</b>{/if}</svelte:element><svelte:element this={'hr'} id="h">dropped</svelte:element><svelte:element this={null} id={boom('no')}>{boom('no')}</svelte:element><svelte:element this={''}>no</svelte:element><svelte:element this={'title'}>a {'</title>&lt;'}</svelte:element><svelte:element this={'x-y'} use:act data-b="1">{name}</svelte:element>
