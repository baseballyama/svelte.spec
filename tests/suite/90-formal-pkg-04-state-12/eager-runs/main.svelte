<script>
	let s0 = $state(1);
	let s1 = $state(10);

	const logs = [];
	const api = (globalThis.__formal_eager_runs = { logs, handlers: [
		() => {
			s0 = 2;
		},
		() => {
			s1 = 20;
		},
		() => {
			s1 = 21;
		},
	] });

	const pending = [];
	const q = (j, request) => new Promise((resolve) => pending.push({ key: `${j}:${request}`, resolve }));
	api.resolve = (key, value) => {
		for (const p of pending) if (p.key === key) p.resolve(value);
	};

	api.runs = [[], [], []];
	$effect(() => {
		api.runs[0].push($state.eager(s0));
	});
	$effect(() => {
		api.runs[1].push(s0);
	});
	$effect(() => {
		api.runs[2].push(($state.eager(s0) + s1));
	});
</script>

<p>{await q(0, s0)}</p>
