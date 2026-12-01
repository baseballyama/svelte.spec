<script module>
	export const a = $state({ count: 0 });
	export function inc() { a.count += 1; }
</script>

<p>{a.count}</p>
