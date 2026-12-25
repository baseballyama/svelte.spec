<script>
	import Pick from './Pick.svelte';
	const o = { children: 'spread children', row: 'spread row' };
	let bound = $state('bound');
</script><output><Pick {...o} /><Pick {...o}> <!-- c --></Pick><Pick {...o}>content</Pick><Pick {...o}>{#snippet children()}content{/snippet}</Pick><Pick {...o}>{#snippet row()}content{/snippet} </Pick><Pick {...o}>content{#snippet row()}content{/snippet}</Pick><Pick {...o}><p>{#snippet row()}content{/snippet}</p></Pick><Pick {...o} bind:children={bound}>content</Pick><Pick children="attribute" {...o}>content</Pick></output>