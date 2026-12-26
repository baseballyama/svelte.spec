<script lang="ts">
	import { log } from './log.js';
	abstract class A<T> {
		public a: number = 1;
		private b = 'b';
		protected c?: T;
		readonly d!: string;
		declare e: number;
		shared: number = 1;
		kept: number = 2;
	}
	interface Shape {}
	class B extends A<number> implements Shape, Iterable<number> {
		override shared: number = 3;
		declare kept: number;
		protected declare readonly f: string;
		public override readonly a = 5;
		static s: number = 1;
	}
	abstract class C extends B {
		abstract m(): void;
		protected abstract n?(): void;
		g: any;
	}
	const b: any = new B();
	const c: any = new (C as any)();
	log(Object.keys(b));
	log(Object.keys(c));
	log('c' in b, 'd' in b, 'e' in b, 'f' in b, b.a, b.shared, b.kept, b.c);
</script>

<p>{Object.keys(new B() as any)}|{('e' in b) as boolean}|{(b as B).kept!}</p>
