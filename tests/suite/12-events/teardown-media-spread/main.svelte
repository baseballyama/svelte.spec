<script>
	let show = $state(true);
	let late = $state({ onplay: null });
	export function update() {
		late = { onplay: () => console.log('late') };
	}
	export function hide() {
		show = false;
	}
</script>

{#if show}
	<video onplay={() => console.log('plain')}></video>
	<video {...{ onplay: () => console.log('spread') }}></video>
	<video {...late}></video>
	<svelte:element this={'video'} onplay={() => console.log('dynamic')}></svelte:element>
{/if}
