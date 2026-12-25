<script>
	import Has from './Has.svelte';
	import Value from './Value.svelte';
</script><output><Has n="self-closing" /><Has n="empty"></Has><Has n="white space"> 	
 </Has><Has n="references">&#32;&#9;&#10;&#13;</Has><Has n="comment"> <!-- c --> <!-- d --></Has><Has n="snippet block"> {#snippet row()}r{/snippet} <!-- c --></Has><Value n="default"> {#snippet row()}r{/snippet}</Value></output>