<script>
	import Widget from './Widget.svelte';
	let { a, s } = $props();
</script>

<label for="id">B</label>
<label>C <input type="text" /></label>
<label>D <div><meter></meter></div></label>
<label>E {#if a}<select></select>{/if}</label>
<label>F <Widget /></label>
<label>G {@render s()}</label>
<label>H <svelte:element this={a} /></label>
<label {...a}>I</label>
<label>J {#snippet t()}<textarea></textarea>{/snippet}</label>
