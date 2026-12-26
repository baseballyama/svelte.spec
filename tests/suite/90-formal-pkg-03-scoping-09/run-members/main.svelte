<script lang="ts">
	import { log } from './log.js';
	interface Shape {}
	abstract class A<T> {
		protected constructor() {}
		public m<U>(this: A<T>, x: U): U {
			return x;
		}
		private get p(): number {
			return 1;
		}
		protected set p(v: number) {}
		private static async n?(): Promise<void> {}
		opt?(): void {}
		abstract gone(): void;
		private static readonly s: number = 1;
		static declare t: number;
		readonly #q?: number = 2;
		readonly 'k' = 3;
		z: T | undefined;
	}
	class B extends (A<number>) implements Shape {
		override m(x: any): any {
			return x;
		}
		protected override readonly z = 4;
		declare private readonly y: string;
	}
	const b: any = new B();
	log(Object.keys(b));
	log('y' in b, b.z);
</script>

<p>{Object.keys(new (B as any)())}|{('z' in b) as boolean}</p>
