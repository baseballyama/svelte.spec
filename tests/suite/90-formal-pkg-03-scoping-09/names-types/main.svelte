<script lang="ts">
	type A = $foo;
	type B<$P extends $$Bound = $> = { [K in keyof $P]: $P[K] } | typeof $$bar;
	interface I extends $Base<typeof $x> {
		a: typeof arguments;
		m($p: $q): asserts $p is $r;
		[k: string]: $any;
	}
	let x: typeof $count = 1;
	let y!: typeof arguments;
	let z: $$Foo.Bar | (($a: typeof $) => $b) | undefined;
	function f<$T extends typeof $count>(this: $This, a?: $a, ...r: $T[]): typeof $$zz {
		return (a as $a) satisfies $b as any;
	}
	class C<$U> extends Array<$V> implements $W<$$X> {
		p: typeof $count | undefined;
	}
	const g = f<typeof $$bar>;
	new C<typeof $count>();
	(f<typeof arguments>).call(undefined as any, <$c>1, x!, y);
</script>
