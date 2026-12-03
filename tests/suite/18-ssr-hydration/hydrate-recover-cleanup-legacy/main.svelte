<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	export let listen = false;
	const log = (m) => listen && console.log(m);
	const o = {
		get w() {
			return undefined;
		},
		set w(v) {
			log('width');
		}
	};
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<svelte:window on:click={() => log('window')} on:resize={() => log('resize')} bind:innerWidth={o.w} />
<svelte:document on:click={() => log('document')} />
<svelte:body on:click={() => log('body')} />

<p>root</p>
<Child />
