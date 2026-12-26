<script module lang="ts">
	const d: any = () => () => {};
	declare class A {
		accessor x: number;
		@d y: number;
		constructor(public z: number);
	}
	export declare class B {
		static accessor x: number;
		@d m(): void;
	}
	@d
	declare class C {}
	export { d };
</script>
