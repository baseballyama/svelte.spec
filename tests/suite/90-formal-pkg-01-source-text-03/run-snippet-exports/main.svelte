<script>
	import * as M from './Child.svelte';
</script>

<p>{Object.keys(M).sort().join(' ')}</p>
{@render M.a('1')}
{@render M.c('2')}
