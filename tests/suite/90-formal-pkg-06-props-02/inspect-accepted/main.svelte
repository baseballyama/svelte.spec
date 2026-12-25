<script module>
	$inspect(1);
	export const m = $inspect(1).with(console.log);
</script>

<script>
	$inspect(1, 2);
	$inspect(...[]);
	$inspect(...[]).with(console.log);
	const a = $inspect(1), b = [$inspect(1), { c: $inspect(1) }];
	function f(p = $inspect(1)) {
		if ($inspect(1)) return $inspect(p).with(console.log);
		for ($inspect(1); ; ) throw $inspect(1);
	}
	class C {
		x = $inspect(1);
		static {
			$inspect(1);
		}
	}
</script>

<p title={$inspect(1)} onclick={() => $inspect(1).with(console.log)}>{$inspect(...[])}</p>
