<script lang="ts">
	function id<T>(value: T): T {
		return value;
	}
	const o: { a?: number } = { a: 1 };
	const values = [
		('x' as unknown as number),
		({ b: 2 } satisfies object).b,
		o.a!,
		<number>3,
		id<string>('y'),
		typeof id<number>,
		(id<number>)(4)
	];
</script>

<p>{values.join(',')}</p>
<p>{(values[0] as string).length}{o!.a! satisfies number}</p>
