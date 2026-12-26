<script lang="ts">
	import { log } from './log.js';
	function f(this: any, a: number, b?: string, c: number = a as number): string {
		return typeof this + a + b + c;
	}
	function is<T extends unknown>(x: T | null): x is T {
		return x !== null;
	}
	function check(x: unknown): asserts x is number {
		if (typeof x !== 'number') log('no number');
	}
	function only(this: { k: number }) {
		return this.k;
	}
	const o: { k: number; only: typeof only; f: typeof f } = { k: 7, only, f };
	log(f(1), f(2, 'x'), f(3, 'y', 4));
	log(is<number>(1), is(null), o.only(), o.f(5));
	check('s');
	check(1);
	let late!: number;
	log(late);
	late = 2;
</script>

<p>{late}|{o.only()}|{is<any>(late as any)}</p>
