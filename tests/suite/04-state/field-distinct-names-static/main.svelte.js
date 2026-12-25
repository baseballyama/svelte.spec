export class A {
	static x() {}
	'@x'() {}
}

export class B {
	static x() {}
	'@x' = $state(0);
}
