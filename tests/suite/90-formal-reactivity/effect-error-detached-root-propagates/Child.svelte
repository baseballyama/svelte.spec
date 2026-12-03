<script lang="ts">
	let { s }: { s: { c: number } } = $props();
	$effect.root(() => {
		$effect(() => {
			const c = s.c;
			console.log('run ' + c);
			if (c > 0) throw new Error('boom' + c);
		});
	});
</script>

<p>child</p>
