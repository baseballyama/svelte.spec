<script lang="ts">
	let x = $state(0);
	$effect(() => {
		console.log('user ' + x);
	});
	function check(v: number) {
		if (v > 0) throw new Error('boom');
		return 'ok';
	}
</script>

<button onclick={() => (x = 1)}>throw</button>
<p>{check(x)}</p>
