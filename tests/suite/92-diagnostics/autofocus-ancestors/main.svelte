<script>
	import Widget from './Widget.svelte';
	let { tag } = $props();
</script>

<svelte:element this={tag} autofocus />
<dialog><Widget><input autofocus /></Widget></dialog>
<input autofocus="false" />
<dialog>{#snippet s()}<input autofocus />{/snippet}</dialog>
