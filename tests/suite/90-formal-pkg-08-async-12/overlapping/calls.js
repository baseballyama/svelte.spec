/** every call of `q`: its arguments, and its promise */
export const calls = [];

export function q(id, request) {
	return new Promise((resolve, reject) => calls.push({ key: [id, request], resolve, reject }));
}
