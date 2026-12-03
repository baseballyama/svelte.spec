<script>
	import Inner from './Inner.svelte';
	const o = {
		get w() {
			return undefined;
		},
		set w(v) {
			console.log('width');
		}
	};
</script>

<svelte:window on:click={() => console.log('window')} on:resize={() => console.log('resize')} bind:innerWidth={o.w} />
<svelte:document on:click={() => console.log('document')} />
<svelte:body on:click={() => console.log('body')} />

<p>outer</p>
<Inner />
