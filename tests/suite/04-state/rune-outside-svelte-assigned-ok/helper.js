export function read() {
	// eslint-disable-next-line no-undef
	$bindable = 42;
	try {
		// eslint-disable-next-line no-undef
		return $bindable;
	} finally {
		// eslint-disable-next-line no-undef
		$bindable = undefined;
	}
}
