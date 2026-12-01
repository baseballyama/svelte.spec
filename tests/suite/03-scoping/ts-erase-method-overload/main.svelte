<script lang="ts">
	class C {
		value: string;
		constructor(a: string);
		constructor(a?: any) {
			this.value = a ?? 'none';
		}
		m(a: string): string;
		m(a: number): number;
		m(a: any) {
			return a;
		}
		static s(): void;
		static s() {
			return 's';
		}
	}
	const c = new C('v');
</script>

<p>{c.value} {c.m('m')} {C.s()}</p>
