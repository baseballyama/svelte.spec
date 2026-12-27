<script>
	let s0 = $state(1);
	let s1 = $state(10);
	const d0 = $derived((s0 + s1));

	const logs = [];
	const api = (globalThis.__formal_eager_once_async = { logs, handlers: [
		() => {
			s0 = 2;
		},
		() => {
			s1 = 20;
		},
	] });

	api.runs = [[], []];
	$effect(() => {
		api.runs[0].push((s0 + $state.eager(s0)));
	});
	$effect(() => {
		api.runs[1].push((d0 + $state.eager(s1)));
	});
</script>

