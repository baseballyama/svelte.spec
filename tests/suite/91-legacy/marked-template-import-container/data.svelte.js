const p = $state({ n: 1, inner: { n: 1 } });

export const proxy = p;
export const inObject = { p };

export function inc() {
	p.n += 1;
	p.inner.n += 1;
}
