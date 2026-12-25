// static fields
export class C0 {
	static x = 1;
	static x = 2;
	static 'x';
}

// static fields and other members
export class C1 {
	static x = 1;
	x = 1;
	static x() {}
	static x = 1;
}
