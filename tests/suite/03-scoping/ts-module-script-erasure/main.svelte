<script module lang="ts">
	interface Hello {
		message: 'hello';
	}
	type Goodbye = { message: 'goodbye' };
	function foo<T>(): string {
		return ''!;
	}
	class Foo<T> {
		public name: string;
		declare bar: string;
		x = 'x' as const;
		constructor(name: string) {
			this.name = name;
		}
	}
	class MyClass implements Hello {
		message = 'hello' as const;
	}
	declare const declared_const: number;
	declare module 'foobar' {}
	export function overload(a: boolean): boolean;
	export function overload(b: string): number;
	export function overload(c: any): any {
		return c;
	}
	export type { Hello };
	const TypedFoo = Foo<true>;
	const typeAssertion = <boolean>true;
	const x = foo<true>();
	export const summary = [new TypedFoo('n').name, 'bar' in new Foo('m'), new MyClass().message, typeAssertion, x === '', overload(true)].join(',');
</script>

<script lang="ts">
	const person = { message: 'goodbye' } satisfies Goodbye;
</script>

<p>{summary} {person.message}</p>
