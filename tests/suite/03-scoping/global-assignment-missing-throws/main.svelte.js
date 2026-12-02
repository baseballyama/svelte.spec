export function assign() {
	try {
		scopingUndeclaredAssignTarget = 1;
		return 'assigned';
	} catch (e) {
		return e.name;
	}
}
