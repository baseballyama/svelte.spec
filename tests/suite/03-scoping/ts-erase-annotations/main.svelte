<script lang="ts">
	abstract class Base {
		abstract describe(): string;
	}
	class A extends Base implements Iterable<number> {
		private x: number = 1;
		protected readonly y = 2;
		public z?: number;
		w!: number;
		static override s = 3;
		override describe(): string {
			return 'a';
		}
		*[Symbol.iterator](): Iterator<number> {}
	}
	function f(this: Window, a: number, b?: string): void {}
	const a = new A();
	const keys = Object.keys(a).join(',');
	const proto = Object.getOwnPropertyNames(Base.prototype).join(',');
</script>

<p>{keys}|{f.length}|{a.describe()}|{proto}|{A.s}</p>
