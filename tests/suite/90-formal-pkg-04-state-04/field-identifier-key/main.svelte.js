const x = 'y';
const o = { x };

// before the state field
export class C0 {
	[`x`] = 1;
	[o.x] = 1;
	[(0, 'x')] = 1;
	x = $state(0);
}

// an identifier after the state field
export class C1 {
	x = $state(0);
	[x] = 1;
}
