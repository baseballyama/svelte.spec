<script>
	import Child from './Child.svelte';
</script>

<p><Child><div></div><td></td></Child></p>
<p><svelte:element this={'b'}><div></div><td></td></svelte:element></p>
<p>{#snippet g()}<div></div><td></td>{/snippet}</p>
<form><b><Child>{#snippet h()}<i><form></form></i>{/snippet}</Child></b></form>
