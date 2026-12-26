<script module>
	const o1 = { a: 1 };
	const o2 = { a: 2 };
	const a1 = [1, 2];
	const f1 = () => 1;
	const f2 = () => 2;
	const codes = new Map([[o1, 'o:1'], [o2, 'o:2'], [a1, 'a:1:1,2'], [f1, 'f:1'], [f2, 'f:2']]);
	const code = (v) =>
		codes.get(v) ?? (v === undefined ? 'u' : v === null ? 'n' : { boolean: 'b:', number: 'i:', string: 's:' }[typeof v] + v);
	let s0 = $state.raw(o1);
	const define = [
		() => customElements.define('x-f1907events-a', class extends HTMLElement {
			set onfoo(v) { console.log('onfoo=' + code(v)); }
			set ONfoo(v) { console.log('ONfoo=' + code(v)); }
			set onclick(v) { console.log('onclick=' + code(v)); }
		}),
		() => customElements.define('x-f1907events-b', class extends HTMLButtonElement {
			set onfoo(v) { console.log('onfoo=' + code(v)); }
		}, { extends: 'button' })
	];
	define[0]();
	define[1]();
</script>

<script>
	export const steps = [
		(els) => els[0].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
		(els) => els[0].dispatchEvent(new Event('click', { bubbles: true, composed: true })),
		() => { s0 = o2; },
		(els) => els[1].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
		(els) => els[2].dispatchEvent(new Event('foo', { bubbles: true, composed: true })),
		(els) => els[2].dispatchEvent(new Event('click', { bubbles: true, composed: true })),
	];
	export { code };
</script>

<x-f1907events-a onfoo={() => console.log('call A')} onclick={() => console.log('call B')} ONfoo={s0}></x-f1907events-a>
<button is="x-f1907events-b" onfoo={() => console.log('call C')}></button>
<x-f1907events-u onfoo={() => console.log('call D')} onclick={() => console.log('call E')}></x-f1907events-u>
