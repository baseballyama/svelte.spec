<script>
	import Show from './Show.svelte';
	const extra = { a: 'spread', b: 'spread', c: 'spread' };
</script>

<Show a="attr" {...extra} b="attr" />
<Show {...extra} {...{ c: 'second', d: 'second' }} />
