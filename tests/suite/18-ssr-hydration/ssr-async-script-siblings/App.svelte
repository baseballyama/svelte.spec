<script>
	import A from './A.svelte';
	import B from './B.svelte';
	const slow = new Promise((_, reject) => setTimeout(() => reject(new Error('slow failed')), 20));
	slow.catch(() => {});
	const quick = new Promise((r) => setTimeout(r, 5));
</script>

<A promise={slow} />
<B promise={quick} />
