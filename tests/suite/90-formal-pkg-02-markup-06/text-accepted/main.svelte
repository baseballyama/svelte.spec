<script>
	import Child from './Child.svelte';
</script>

<table><tbody><tr><td>x</td></tr></tbody></table>
<table><Child>x</Child></table>
<table><svelte:element this={'tr'}>x</svelte:element></table>
<table>{#snippet g()}x{/snippet}</table>
<table><template>x</template></table>
<select>x</select>
